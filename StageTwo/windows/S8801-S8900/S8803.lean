import Direct300.Schedule

namespace Direct300.S8803

def slice : Slice := ⟨30240411876, 30243693434, 102488860953, 102500504904, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205098 := by decide +kernel

def plan : Schedule 30240411876 30243693434 102488860953 102500504904 :=
  .leaf slice bounds.1

end Direct300.S8803
