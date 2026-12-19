import Direct300.Schedule

namespace Direct300.S8716

def slice : Slice := ⟨29954854986, 29958137940, 101475837356, 101487481303, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205185 := by decide +kernel

def plan : Schedule 29954854986 29958137940 101475837356 101487481303 :=
  .leaf slice bounds.1

end Direct300.S8716
