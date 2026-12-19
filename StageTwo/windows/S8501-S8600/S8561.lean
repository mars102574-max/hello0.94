import Direct300.Schedule

namespace Direct300.S8561

def slice : Slice := ⟨29445800528, 29449086010, 99671025196, 99682669147, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205343 := by decide +kernel

def plan : Schedule 29445800528 29449086010 99671025196 99682669147 :=
  .leaf slice bounds.1

end Direct300.S8561
