"""Versioned experiment configuration."""

from __future__ import annotations

from decimal import Decimal
from pathlib import Path
from typing import Annotated, Literal

import yaml
from pydantic import BaseModel, ConfigDict, Field, field_validator, model_validator

from genesis.core.expr import parse
from genesis.core.verify import CheckPolicy
from genesis.domains.constants.models import Rational


class ConfigModel(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)


class Box(ConfigModel):
    kind: Literal["pcf_box"] = "pcf_box"
    deg_a: int = Field(default=2, ge=0, le=12)
    deg_b: int = Field(default=1, ge=0, le=6)
    range_a: int = Field(default=4, ge=1)
    range_b: int = Field(default=4, ge=1)


class Family(ConfigModel):
    kind: Literal["apery", "general", "fast"]
    k: int = Field(default=3, ge=1, le=6)
    cmax: int = Field(default=2, ge=1)
    amax: int = Field(default=4, ge=1)
    low_range: int = Field(default=4, ge=0)
    bound: int = Field(default=6, ge=1, le=16)
    roots: list[list[int]] | None = None

    @model_validator(mode="after")
    def check_kind(self) -> Family:
        if self.kind == "apery" and self.k != 3:
            raise ValueError("the current Apery generator requires k=3")
        if self.roots is not None and (self.kind != "fast" or not self.roots):
            raise ValueError("roots require the fast generator and a nonempty list")
        return self


class QuadLin(ConfigModel):
    kind: Literal["quadlin"] = "quadlin"
    numerator_range: int = Field(default=4, ge=1)
    lead_max: int = Field(default=4, ge=1)
    low_range: int = Field(default=4, ge=0)
    bound: int = Field(default=6, ge=1, le=16)


class Relations(ConfigModel):
    kind: Literal["relations"] = "relations"
    basis: list[str] = Field(min_length=2)


class CMF(ConfigModel):
    kind: Literal["cmf"] = "cmf"
    mode: Literal["sample", "constraints"] = "sample"
    degree: int = Field(default=3, ge=2, le=4)
    coeff_range: int = Field(default=1, ge=1, le=3)
    sample_size: int = Field(default=10000, ge=1, le=100000)
    seed: int = Field(default=20261103, ge=0)
    control: bool = False
    prefix_length: int = Field(default=2, ge=0, le=4)
    exact_degree: bool = True
    exclude_listed_fields: bool = False


class PFQ3(ConfigModel):
    kind: Literal["pfq3"] = "pfq3"
    start: list[Rational] = Field(min_length=5, max_length=5)
    directions: list[list[Annotated[int, Field(strict=True)]]] = Field(
        min_length=1, max_length=1000
    )

    @field_validator("directions")
    @classmethod
    def valid_directions(cls, values: list[list[int]]) -> list[list[int]]:
        if any(len(v) != 5 or not any(v) or any(abs(x) > 3 for x in v) for v in values):
            raise ValueError("3F2 directions require five integers within -3..3 and a nonzero step")
        if len({tuple(v) for v in values}) != len(values):
            raise ValueError("duplicate 3F2 direction")
        return values


Generator = Annotated[Box | Family | QuadLin | Relations | CMF | PFQ3, Field(discriminator="kind")]


class ExperimentConfig(ConfigModel):
    schema_version: Literal[1] = 1
    name: str = Field(min_length=1)
    generator: Generator
    targets: list[str] = Field(default_factory=list)
    method: Literal["pslq", "lll"] = "pslq"
    search_dps: int = Field(default=60, ge=30, le=200)
    maxcoeff: int = Field(default=5000, ge=1)
    min_rate: Decimal = Field(default=Decimal("1.26"), ge=Decimal("1.26"))
    workers: int = Field(default=8, ge=1, le=48)
    budget_cpu_hours: Decimal = Field(default=Decimal("1"), gt=0, le=32)
    workspace: str = "results"
    check: CheckPolicy = CheckPolicy()

    @model_validator(mode="after")
    def check_expressions(self) -> ExperimentConfig:
        if not isinstance(self.generator, Relations) and not self.targets:
            raise ValueError("PCF experiments require targets")
        for value in (
            self.generator.basis if isinstance(self.generator, Relations) else self.targets
        ):
            parse(value)
        return self


def load_config(path: Path) -> ExperimentConfig:
    """Read a single YAML configuration; reject duplicate fields."""

    class Loader(yaml.SafeLoader):
        pass

    def mapping(loader: Loader, node: yaml.MappingNode) -> dict[str, object]:
        out: dict[str, object] = {}
        for key_node, value_node in node.value:
            key = loader.construct_object(key_node)
            if not isinstance(key, str) or key in out:
                raise ValueError("duplicate or non-text YAML key")
            out[key] = loader.construct_object(value_node)
        return out

    Loader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, mapping)
    try:
        config = ExperimentConfig.model_validate(yaml.load(path.read_text(), Loader=Loader))
    except yaml.YAMLError as error:
        raise ValueError(f"invalid YAML: {error}") from error
    # Resolve workspace before freezing the run configuration.
    workspace = Path(config.workspace)
    if not workspace.is_absolute():
        config = config.model_copy(update={"workspace": str((Path.cwd() / workspace).resolve())})
    return config
