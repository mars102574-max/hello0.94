import Direct300.Schedule

namespace Direct300.S8249

def slice : Slice := ⟨28419915664, 28423206386, 96038112981, 96049756931, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205671 := by decide +kernel

def plan : Schedule 28419915664 28423206386 96038112981 96049756931 :=
  .leaf slice bounds.1

end Direct300.S8249
