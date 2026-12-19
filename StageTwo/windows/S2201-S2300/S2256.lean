import Direct300.Schedule

namespace Direct300.S2256

def slice : Slice := ⟨8249668229, 8253153109, 26253682245, 26265327254, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217805 := by decide +kernel

def plan : Schedule 8249668229 8253153109 26253682245 26265327254 :=
  .leaf slice bounds.1

end Direct300.S2256
