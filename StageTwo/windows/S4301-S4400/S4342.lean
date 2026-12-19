import Direct300.Schedule

namespace Direct300.S4342

def slice : Slice := ⟨15401870265, 15405254530, 50545171912, 50556816923, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211517 := by decide +kernel

def plan : Schedule 15401870265 15405254530 50545171912 50556816923 :=
  .leaf slice bounds.1

end Direct300.S4342
