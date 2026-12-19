import Direct300.Schedule

namespace Direct300.S7268

def slice : Slice := ⟨25183084385, 25186393101, 84615398616, 84627042567, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206795 := by decide +kernel

def plan : Schedule 25183084385 25186393101 84615398616 84627042567 :=
  .leaf slice bounds.1

end Direct300.S7268
