import Direct300.Schedule

namespace Direct300.S7945

def slice : Slice := ⟨27418730965, 27422027003, 92498352364, 92509996311, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206003 := by decide +kernel

def plan : Schedule 27418730965 27422027003 92498352364 92509996311 :=
  .leaf slice bounds.1

end Direct300.S7945
