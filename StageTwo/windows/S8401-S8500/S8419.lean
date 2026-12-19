import Direct300.Schedule

namespace Direct300.S8419

def slice : Slice := ⟨28979093986, 28982381827, 98017584380, 98029228331, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205491 := by decide +kernel

def plan : Schedule 28979093986 28982381827 98017584380 98029228331 :=
  .leaf slice bounds.1

end Direct300.S8419
