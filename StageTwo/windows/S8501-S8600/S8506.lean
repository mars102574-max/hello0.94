import Direct300.Schedule

namespace Direct300.S8506

def slice : Slice := ⟨29265073627, 29268360017, 99030607978, 99042251928, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205400 := by decide +kernel

def plan : Schedule 29265073627 29268360017 99030607978 99042251928 :=
  .leaf slice bounds.1

end Direct300.S8506
