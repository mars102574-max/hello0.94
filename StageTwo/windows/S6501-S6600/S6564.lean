import Direct300.Schedule

namespace Direct300.S6564

def slice : Slice := ⟨22848689682, 22852013018, 76418058234, 76429702184, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207709 := by decide +kernel

def plan : Schedule 22848689682 22852013018 76418058234 76429702184 :=
  .leaf slice bounds.1

end Direct300.S6564
