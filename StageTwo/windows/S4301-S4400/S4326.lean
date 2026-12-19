import Direct300.Schedule

namespace Direct300.S4326

def slice : Slice := ⟨15347717353, 15351102169, 50358851762, 50370496773, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211551 := by decide +kernel

def plan : Schedule 15347717353 15351102169 50358851762 50370496773 :=
  .leaf slice bounds.1

end Direct300.S4326
