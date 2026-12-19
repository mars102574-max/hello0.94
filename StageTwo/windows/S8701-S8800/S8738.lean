import Direct300.Schedule

namespace Direct300.S8738

def slice : Slice := ⟨30027076266, 30030358866, 101732004241, 101743648191, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205163 := by decide +kernel

def plan : Schedule 30027076266 30030358866 101732004241 101743648191 :=
  .leaf slice bounds.1

end Direct300.S8738
