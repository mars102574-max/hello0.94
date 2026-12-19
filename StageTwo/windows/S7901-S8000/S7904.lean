import Direct300.Schedule

namespace Direct300.S7904

def slice : Slice := ⟨27283577997, 27286874769, 92020950437, 92032594385, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206049 := by decide +kernel

def plan : Schedule 27283577997 27286874769 92020950437 92032594385 :=
  .leaf slice bounds.1

end Direct300.S7904
