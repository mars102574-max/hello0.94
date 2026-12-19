import Direct300.Schedule

namespace Direct300.S8740

def slice : Slice := ⟨30033641450, 30036924018, 101755292139, 101766936090, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205161 := by decide +kernel

def plan : Schedule 30033641450 30036924018 101755292139 101766936090 :=
  .leaf slice bounds.1

end Direct300.S8740
