import Direct300.Schedule

namespace Direct300.S8661

def slice : Slice := ⟨29774267549, 29777551395, 100835420137, 100847064087, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205241 := by decide +kernel

def plan : Schedule 29774267549 29777551395 100835420137 100847064087 :=
  .leaf slice bounds.1

end Direct300.S8661
