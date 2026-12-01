module

public import Common.TensorCategory.Center
public import Common.TensorCategory.Duals
public import Common.TensorCategory.Fusion
public import Common.TensorCategory.Vec

/-!
# Names in the overview

The list below contains the names used in `OVERVIEW.md`. Lean checks that they exist.
-/

/-- The names used in `OVERVIEW.md`. -/
public def overviewNames : List Lean.Name := [
  ``TensorCategory.leftDual,
  ``TensorCategory.ev,
  ``TensorCategory.coev,
  ``TensorCategory.coev_ev,
  ``TensorCategory.ev_coev,
  ``TensorCategory.rightDual,
  ``TensorCategory.rightEv,
  ``TensorCategory.rightCoev,
  ``TensorCategory.IsSemisimple,
  ``TensorCategory.HasFinitelyManySimples,
  ``TensorCategory.IsScalar,
  ``TensorCategory.IsSplit,
  ``TensorCategory.IsWeakMultifusion,
  ``TensorCategory.IsWeakFusion,
  ``TensorCategory.IsMultifusion,
  ``TensorCategory.IsFusion,
  ``TensorCategory.isFusion_iff,
  ``TensorCategory.isWeakFusion_iff_isFusion,
  ``TensorCategory.IsScalar.simple,
  ``TensorCategory.Vec.isFusion,
  ``TensorCategory.Center.halfBraiding_hexagon,
  ``TensorCategory.Center.braiding_hom_f]
