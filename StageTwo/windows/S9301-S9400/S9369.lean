import Direct300.Schedule

namespace Direct300.S9369

def slice : Slice := ⟨32095277175, 32098549994, 109079336317, 109090980266, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204552 := by decide +kernel

def plan : Schedule 32095277175 32098549994 109079336317 109090980266 :=
  .leaf slice bounds.1

end Direct300.S9369
