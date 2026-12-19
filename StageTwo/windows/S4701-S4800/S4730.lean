import Direct300.Schedule

namespace Direct300.S4730

def slice : Slice := ⟨16712352340, 16715723565, 55063055022, 55074698973, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210702 := by decide +kernel

def plan : Schedule 16712352340 16715723565 55063055022 55074698973 :=
  .leaf slice bounds.1

end Direct300.S4730
