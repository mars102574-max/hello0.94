import Direct300.Schedule

namespace Direct300.S4223

def slice : Slice := ⟨14998894775, 15002283194, 49159415791, 49171060802, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211777 := by decide +kernel

def plan : Schedule 14998894775 15002283194 49159415791 49171060802 :=
  .leaf slice bounds.1

end Direct300.S4223
