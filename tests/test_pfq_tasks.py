from pathlib import Path

from genesis.domains.constants.config import load_config
from genesis.domains.constants.pfq_tasks import search


def test_pfq3_catalan_control_builds_auditable_independent_pcfs() -> None:
    config = load_config(Path("configs/pfq3_catalan_control.yaml"))
    parameters = {
        "start": [
            {"numerator": "1", "denominator": "1"},
            {"numerator": "1", "denominator": "1"},
            {"numerator": "1", "denominator": "2"},
            {"numerator": "5", "denominator": "2"},
            {"numerator": "5", "denominator": "2"},
        ],
        "direction": [1, 1, 1, 2, 2],
    }

    result = search(parameters, config)

    audit = result["audit"]
    assert audit["outcome"] == "completed"
    assert audit["trajectory"]["value_map_certified"] is False
    assert audit["trajectory"]["final_a"] == audit["pcfs"][0]["a"]
    assert len(audit["pcfs"]) == 3
    assert audit["pcfs"][0]["screen"]["stage"] == "relation_search"
    assert result["candidates"]


def test_pfq3_singular_path_is_a_completed_unsupported_audit() -> None:
    config = load_config(Path("configs/pfq3_catalan_control.yaml"))
    parameters = {
        "start": [
            {"numerator": "1", "denominator": "1"},
            {"numerator": "1", "denominator": "1"},
            {"numerator": "1", "denominator": "2"},
            {"numerator": "5", "denominator": "2"},
            {"numerator": "5", "denominator": "2"},
        ],
        "direction": [0, 0, 0, 0, 0],
    }

    result = search(parameters, config)

    assert result["candidates"] == []
    assert result["audit"]["outcome"] == "unsupported_path"
    assert result["audit"]["trajectory"] is None


def test_pfq3_rejects_expression_text_in_rational_parameters() -> None:
    config = load_config(Path("configs/pfq3_catalan_control.yaml"))
    parameters = {
        "start": [
            {"numerator": "1+1", "denominator": "1"},
            {"numerator": "1", "denominator": "1"},
            {"numerator": "1", "denominator": "2"},
            {"numerator": "5", "denominator": "2"},
            {"numerator": "5", "denominator": "2"},
        ],
        "direction": [1, 1, 1, 2, 2],
    }

    try:
        search(parameters, config)
    except ValueError as error:
        assert "integer text" in str(error)
    else:
        raise AssertionError("expression text must not be accepted as a rational")


def test_pfq3_tasks_preserve_exact_inputs_and_reject_invalid_directions() -> None:
    import pytest
    from pydantic import ValidationError

    from genesis.domains.constants.config import ExperimentConfig
    from genesis.domains.constants.generators import generate_tasks

    config = load_config(Path("configs/pfq3_catalan_control.yaml"))
    tasks = list(generate_tasks(config))
    assert len(tasks) == 1
    assert tasks[0]["kind"] == "pfq3"
    assert tasks[0]["start"] == config.generator.model_dump()["start"]
    for direction in ([1, 0], [0] * 5, [4, 0, 0, 0, 0], [True, 0, 0, 0, 0]):
        data = config.model_dump()
        data["generator"]["directions"] = [direction]
        with pytest.raises(ValidationError):
            ExperimentConfig.model_validate(data)
