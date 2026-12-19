import Direct300.Schedule

namespace Direct300.S8990

def slice : Slice := ⟨30853787529, 30857066134, 104666279493, 104677923444, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204913 := by decide +kernel

def plan : Schedule 30853787529 30857066134 104666279493 104677923444 :=
  .leaf slice bounds.1

end Direct300.S8990
