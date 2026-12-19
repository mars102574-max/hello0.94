import Direct300.Schedule

namespace Direct300.S5699

def slice : Slice := ⟨19965359424, 19968703248, 66346041998, 66357685948, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208989 := by decide +kernel

def plan : Schedule 19965359424 19968703248 66346041998 66357685948 :=
  .leaf slice bounds.1

end Direct300.S5699
