import Direct300.Schedule

namespace Direct300.S4732

def slice : Slice := ⟨16719094758, 16722465920, 55086342923, 55097986872, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210698 := by decide +kernel

def plan : Schedule 16719094758 16722465920 55086342923 55097986872 :=
  .leaf slice bounds.1

end Direct300.S4732
