import Direct300.Schedule

namespace Direct300.S8387

def slice : Slice := ⟨28873874229, 28877162607, 97644977999, 97656621949, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205524 := by decide +kernel

def plan : Schedule 28873874229 28877162607 97644977999 97656621949 :=
  .leaf slice bounds.1

end Direct300.S8387
