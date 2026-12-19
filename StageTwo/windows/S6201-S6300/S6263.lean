import Direct300.Schedule

namespace Direct300.S6263

def slice : Slice := ⟨21847350753, 21850680867, 72913229464, 72924873412, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208133 := by decide +kernel

def plan : Schedule 21847350753 21850680867 72913229464 72924873412 :=
  .leaf slice bounds.1

end Direct300.S6263
