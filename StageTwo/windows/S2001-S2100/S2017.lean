import Direct300.Schedule

namespace Direct300.S2017

def slice : Slice := ⟨7414689339, 7418192018, 23470524990, 23482170003, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 218918 := by decide +kernel

def plan : Schedule 7414689339 7418192018 23470524990 23482170003 :=
  .leaf slice bounds.1

end Direct300.S2017
