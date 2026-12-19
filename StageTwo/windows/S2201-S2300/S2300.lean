import Direct300.Schedule

namespace Direct300.S2300

def slice : Slice := ⟨8402937101, 8406418929, 26766062662, 26777707671, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217615 := by decide +kernel

def plan : Schedule 8402937101 8406418929 26766062662 26777707671 :=
  .leaf slice bounds.1

end Direct300.S2300
