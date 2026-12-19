import Direct300.Schedule

namespace Direct300.S8904

def slice : Slice := ⟨30571768890, 30575048844, 103664899844, 103676543791, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204998 := by decide +kernel

def plan : Schedule 30571768890 30575048844 103664899844 103676543791 :=
  .leaf slice bounds.1

end Direct300.S8904
