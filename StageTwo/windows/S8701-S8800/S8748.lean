import Direct300.Schedule

namespace Direct300.S8748

def slice : Slice := ⟨30059901543, 30063183983, 101848443735, 101860087686, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205153 := by decide +kernel

def plan : Schedule 30059901543 30063183983 101848443735 101860087686 :=
  .leaf slice bounds.1

end Direct300.S8748
