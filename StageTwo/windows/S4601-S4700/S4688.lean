import Direct300.Schedule

namespace Direct300.S4688

def slice : Slice := ⟨16570732527, 16574105074, 54574009148, 54585653098, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210785 := by decide +kernel

def plan : Schedule 16570732527 16574105074 54574009148 54585653098 :=
  .leaf slice bounds.1

end Direct300.S4688
