import Direct300.Schedule

namespace Direct300.S8337

def slice : Slice := ⟨28709433824, 28712723046, 97062780531, 97074424479, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205577 := by decide +kernel

def plan : Schedule 28709433824 28712723046 97062780531 97074424479 :=
  .leaf slice bounds.1

end Direct300.S8337
