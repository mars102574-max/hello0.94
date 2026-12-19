import Direct300.Schedule

namespace Direct300.S7946

def slice : Slice := ⟨27422027003, 27425323024, 92509996311, 92521640262, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206002 := by decide +kernel

def plan : Schedule 27422027003 27425323024 92509996311 92521640262 :=
  .leaf slice bounds.1

end Direct300.S7946
