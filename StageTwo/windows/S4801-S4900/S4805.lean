import Direct300.Schedule

namespace Direct300.S4805

def slice : Slice := ⟨16965107717, 16968476612, 55936351228, 55947995179, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210556 := by decide +kernel

def plan : Schedule 16965107717 16968476612 55936351228 55947995179 :=
  .leaf slice bounds.1

end Direct300.S4805
