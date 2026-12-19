import Direct300.Schedule

namespace Direct300.S7944

def slice : Slice := ⟨27415434909, 27418730965, 92486708415, 92498352364, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206004 := by decide +kernel

def plan : Schedule 27415434909 27418730965 92486708415 92498352364 :=
  .leaf slice bounds.1

end Direct300.S7944
