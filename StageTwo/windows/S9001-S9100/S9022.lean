import Direct300.Schedule

namespace Direct300.S9022

def slice : Slice := ⟨30958695155, 30961973262, 105038885872, 105050529824, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204882 := by decide +kernel

def plan : Schedule 30958695155 30961973262 105038885872 105050529824 :=
  .leaf slice bounds.1

end Direct300.S9022
