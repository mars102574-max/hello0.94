import Direct300.Schedule

namespace Direct300.S8834

def slice : Slice := ⟨30342132751, 30345413814, 102849823386, 102861467333, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205067 := by decide +kernel

def plan : Schedule 30342132751 30345413814 102849823386 102861467333 :=
  .leaf slice bounds.1

end Direct300.S8834
