import Direct300.Schedule

namespace Direct300.S6533

def slice : Slice := ⟨22745655368, 22748979386, 76057095803, 76068739753, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207752 := by decide +kernel

def plan : Schedule 22745655368 22748979386 76057095803 76068739753 :=
  .leaf slice bounds.1

end Direct300.S6533
