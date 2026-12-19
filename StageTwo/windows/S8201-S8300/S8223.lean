import Direct300.Schedule

namespace Direct300.S8223

def slice : Slice := ⟨28334350877, 28337642045, 95735370297, 95747014246, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205698 := by decide +kernel

def plan : Schedule 28334350877 28337642045 95735370297 95747014246 :=
  .leaf slice bounds.1

end Direct300.S8223
