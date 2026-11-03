# Local dictionary source

The optional Cohen dictionary text belongs at `data/known/cohen_dictionary.txt`.
Git ignores this file. The repository does not distribute the full paper text.

Source: Henri Cohen, *Continued Fractions of Polynomial Type: Theory and
Encyclopedic Dictionary*, [arXiv:2607.06581](https://arxiv.org/abs/2607.06581).
The current local extract uses version 2.

Supply a text extract of the paper at this path to run the dictionary index.
The slow dictionary integration test runs only when the local file is present.
The other tests do not need this file. Dictionary hits are hints until an exact
equivalence certificate is checked.
