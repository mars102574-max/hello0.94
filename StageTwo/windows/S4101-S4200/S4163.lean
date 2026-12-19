import Direct300.Schedule

namespace Direct300.S4163

def slice : Slice := ⟨14795524430, 14798914992, 48460715227, 48472360236, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211911 := by decide +kernel

def plan : Schedule 14795524430 14798914992 48460715227 48472360236 :=
  .leaf slice bounds.1

end Direct300.S4163
