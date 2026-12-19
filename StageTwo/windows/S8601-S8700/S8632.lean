import Direct300.Schedule

namespace Direct300.S8632

def slice : Slice := ⟨29679028940, 29682313258, 100497745604, 100509389554, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205270 := by decide +kernel

def plan : Schedule 29679028940 29682313258 100497745604 100509389554 :=
  .leaf slice bounds.1

end Direct300.S8632
