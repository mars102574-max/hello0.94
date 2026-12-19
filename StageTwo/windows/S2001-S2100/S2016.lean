import Direct300.Schedule

namespace Direct300.S2016

def slice : Slice := ⟨7411186582, 7414689339, 23458879983, 23470524990, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218923 := by decide +kernel

def plan : Schedule 7411186582 7414689339 23458879983 23470524990 :=
  .leaf slice bounds.1

end Direct300.S2016
