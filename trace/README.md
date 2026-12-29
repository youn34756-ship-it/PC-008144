# Technical trajectory

[tools.jsonl](tools.jsonl) contains selected time-stamped excerpts exported from Codex tool calls and outputs during work on PC-8144. It uses a custom JSON Lines format. The fields give the UTC time, event kind, originating step and excerpt. Matching call and output events use the same step. Calls may use temporary session helper names and contain preliminary or failed code.

The export omits unrelated activity, private context, machine paths, external page contents and most routine output. Calls are truncated to 950 characters and diagnostics to selected lines. It ends during the final proof development. The [build record](../check_output.txt) contains the subsequent verification, and [README](../README.md) gives the commands for reproducing the result independently.
