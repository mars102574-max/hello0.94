import Direct300.Schedule

namespace Direct300.S4204

def slice : Slice := ⟨14934508068, 14937897162, 48938160613, 48949805622, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211819 := by decide +kernel

def plan : Schedule 14934508068 14937897162 48938160613 48949805622 :=
  .leaf slice bounds.1

end Direct300.S4204
