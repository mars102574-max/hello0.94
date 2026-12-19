import Direct300.Schedule

namespace Direct300.S2656

def slice : Slice := ⟨9638355848, 9641815100, 30911686018, 30923331027, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216204 := by decide +kernel

def plan : Schedule 9638355848 9641815100 30911686018 30923331027 :=
  .leaf slice bounds.1

end Direct300.S2656
