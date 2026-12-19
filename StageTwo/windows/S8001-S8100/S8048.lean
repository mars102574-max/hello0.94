import Direct300.Schedule

namespace Direct300.S8048

def slice : Slice := ⟨27758129581, 27761423794, 93697679150, 93709323101, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205889 := by decide +kernel

def plan : Schedule 27758129581 27761423794 93697679150 93709323101 :=
  .leaf slice bounds.1

end Direct300.S8048
