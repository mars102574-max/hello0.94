import Direct300.Schedule

namespace Direct300.S4804

def slice : Slice := ⟨16961738792, 16965107717, 55924707281, 55936351228, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210558 := by decide +kernel

def plan : Schedule 16961738792 16965107717 55924707281 55936351228 :=
  .leaf slice bounds.1

end Direct300.S4804
