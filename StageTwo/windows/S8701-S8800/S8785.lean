import Direct300.Schedule

namespace Direct300.S8785

def slice : Slice := ⟨30181341102, 30184622948, 102279269864, 102290913815, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205116 := by decide +kernel

def plan : Schedule 30181341102 30184622948 102279269864 102290913815 :=
  .leaf slice bounds.1

end Direct300.S8785
