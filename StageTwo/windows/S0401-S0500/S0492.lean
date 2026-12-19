import Direct300.Schedule

namespace Direct300.S0492

def slice : Slice := ⟨1938111420, 1941850195, 5721039560, 5732671530, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233674 := by decide +kernel

def plan : Schedule 1938111420 1941850195 5721039560 5732671530 :=
  .leaf slice bounds.1

end Direct300.S0492
