import Direct300.Schedule

namespace Direct300.S1254

def slice : Slice := ⟨4715062326, 4718642569, 14585382799, 14597027808, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223766 := by decide +kernel

def plan : Schedule 4715062326 4718642569 14585382799 14597027808 :=
  .leaf slice bounds.1

end Direct300.S1254
