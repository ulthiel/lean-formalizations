# Literature

For each source from which results are formalized, a page lists these results with their status
and their Lean declarations, the corrections to the source, and comments on it, for instance on
definitions or conventions that differ from ours or on a different proof. A result is

* *formalized* if the Lean statement is equivalent to the statement of the source, up to the
  conventions of this manual;
* *formalized more generally* if the Lean statement implies the statement of the source, but not
  conversely, for instance because it has weaker hypotheses;
* *partially formalized* if Lean checks only some of the claims or cases of the statement, for
  instance under an additional hypothesis;
* *formalized with correction* if the statement of the source is not correct as stated and Lean
  checks a corrected statement.

For every status other than *formalized*, a few words at the status say what the difference is. A
correction states what the source says, the correct statement, and the reason, a proof or a
counterexample. Results that are not formalized are not listed.

```literature-overview
```
