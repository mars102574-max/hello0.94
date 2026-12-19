import Direct300.Schedule

namespace Direct300.S1516

def slice : Slice := ⟨5648851118, 5652399995, 17636375267, 17648020276, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221805 := by decide +kernel

def plan : Schedule 5648851118 5652399995 17636375267 17648020276 :=
  .leaf slice bounds.1

end Direct300.S1516
