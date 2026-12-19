import Direct300.Schedule

namespace Direct300.S4162

def slice : Slice := ⟨14792133831, 14795524430, 48449070216, 48460715227, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211913 := by decide +kernel

def plan : Schedule 14792133831 14795524430 48449070216 48460715227 :=
  .leaf slice bounds.1

end Direct300.S4162
