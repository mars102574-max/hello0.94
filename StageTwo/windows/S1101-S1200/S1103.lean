import Direct300.Schedule

namespace Direct300.S1103

def slice : Slice := ⟨4173214928, 4176812644, 12828172998, 12839804968, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224858 := by decide +kernel

def plan : Schedule 4173214928 4176812644 12828172998 12839804968 :=
  .leaf slice bounds.1

end Direct300.S1103
