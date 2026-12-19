import Direct300.Schedule

namespace Direct300.S2415

def slice : Slice := ⟨8802905314, 8806379456, 28105238745, 28116883754, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217134 := by decide +kernel

def plan : Schedule 8802905314 8806379456 28105238745 28116883754 :=
  .leaf slice bounds.1

end Direct300.S2415
