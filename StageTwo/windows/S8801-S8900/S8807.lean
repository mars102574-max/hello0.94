import Direct300.Schedule

namespace Direct300.S8807

def slice : Slice := ⟨30253538011, 30256819505, 102535436749, 102547080699, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205094 := by decide +kernel

def plan : Schedule 30253538011 30256819505 102535436749 102547080699 :=
  .leaf slice bounds.1

end Direct300.S8807
