import Direct300.Schedule

namespace Direct300.S1330

def slice : Slice := ⟨4986789894, 4990360352, 15470403514, 15482048523, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223154 := by decide +kernel

def plan : Schedule 4986789894 4990360352 15470403514 15482048523 :=
  .leaf slice bounds.1

end Direct300.S1330
