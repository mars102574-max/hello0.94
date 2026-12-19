import Direct300.Schedule

namespace Direct300.S1929

def slice : Slice := ⟨7106138485, 7109648303, 22445764160, 22457409170, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219364 := by decide +kernel

def plan : Schedule 7106138485 7109648303 22445764160 22457409170 :=
  .leaf slice bounds.1

end Direct300.S1929
