import Direct300.Schedule

namespace Direct300.S4309

def slice : Slice := ⟨15290170196, 15293555600, 50160886603, 50172531612, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211588 := by decide +kernel

def plan : Schedule 15290170196 15293555600 50160886603 50172531612 :=
  .leaf slice bounds.1

end Direct300.S4309
