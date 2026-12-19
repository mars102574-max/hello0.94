import Direct300.Schedule

namespace Direct300.S8593

def slice : Slice := ⟨29550927787, 29554212743, 100043631577, 100055275527, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205310 := by decide +kernel

def plan : Schedule 29550927787 29554212743 100043631577 100055275527 :=
  .leaf slice bounds.1

end Direct300.S8593
