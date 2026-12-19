import Direct300.Schedule

namespace Direct300.S4224

def slice : Slice := ⟨15002283194, 15005671577, 49171060802, 49182705808, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 211774 := by decide +kernel

def plan : Schedule 15002283194 15005671577 49171060802 49182705808 :=
  .leaf slice bounds.1

end Direct300.S4224
